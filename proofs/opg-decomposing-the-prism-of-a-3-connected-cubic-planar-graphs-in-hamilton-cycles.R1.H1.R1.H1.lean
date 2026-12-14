import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1

-- Proof of opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1.H1.R1.H1
-- Constructive proof of the Rosenfeld-Xiang B-Y chord-gadget prism decomposition theorem
-- (generalizing Gadgets G1, G3, G5_1, G6 of Rosenfeld & Xiang, DMTCS 16:2 (2015), 111-124,
-- and Alspach & Rosenfeld, Graphs Combin. 2 (1986), 1-8).

namespace OMA.Proof_opg_prism_r1_h1_r1_h1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

private def layer₁ (tog : Bool) (m : ℕ) : Fin 2 :=
  if ((m % 2 == 0) != tog) then 1 else 0

private def layer₂ (tog : Bool) (m : ℕ) : Fin 2 :=
  if ((m % 2 == 0) != tog) then 0 else 1

private def v₁ {V : Type} {k : ℕ} (φ : Fin k ≃ V) (tog : Bool) (i : Fin k) : V × Fin 2 :=
  (φ i, layer₁ tog i.1)

private def v₂ {V : Type} {k : ℕ} (φ : Fin k ≃ V) (tog : Bool) (i : Fin k) : V × Fin 2 :=
  (φ i, layer₂ tog i.1)

private theorem layer₁_ne_layer₂ (tog : Bool) (m : ℕ) : layer₁ tog m ≠ layer₂ tog m := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm with h | h <;> cases tog <;> simp [layer₁, layer₂, h]

private theorem layer₂_eq_layer₁_succ (tog : Bool) (m : ℕ) : layer₂ tog m = layer₁ tog (m + 1) := by
  have hm : (m % 2 = 0 ∧ (m + 1) % 2 = 1) ∨ (m % 2 = 1 ∧ (m + 1) % 2 = 0) := by omega
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases tog <;> simp [layer₁, layer₂, h1, h2]

private theorem layer_eq_of_mod_eq (tog : Bool) {a b : ℕ} (h : a % 2 = b % 2) :
    layer₁ tog a = layer₁ tog b ∧ layer₂ tog a = layer₂ tog b := by
  simp [layer₁, layer₂, h]

private theorem layer_cross_of_mod_ne (tog : Bool) {a b : ℕ} (h : a % 2 ≠ b % 2) :
    layer₁ tog a = layer₂ tog b ∧ layer₂ tog a = layer₁ tog b := by
  have hab : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by omega
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases tog <;> simp [layer₁, layer₂, ha, hb]

private def AllowedEdge {V : Type} (n : ℕ) (_hn : 2 ≤ n) (φ : Fin (2 * n) ≃ V)
    (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n)))
    (b : Bool) (e : Sym2 (V × Fin 2)) : Prop :=
  (∃ i : Fin (2 * n), (i ∈ S ↔ b = false) ∧ e = s((φ i, 0), (φ i, 1))) ∨
  (∃ i : Fin (2 * n), e = s((φ i, layer₂ (!b) i.1),
    (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩, layer₂ (!b) i.1))) ∨
  (∃ (u : Fin (2 * n)) (lyr : Fin 2), (u ∈ S ↔ b = true) ∧
    e = s((φ u, lyr), (φ (τ u), lyr)))

private theorem zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide

private theorem allowedEdge_disjoint {V : Type} [DecidableEq V]
    (n : ℕ) (hn : 2 ≤ n) (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n))
    (hτ : ∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n))
    (S : Finset (Fin (2 * n))) (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    (e : Sym2 (V × Fin 2)) :
    AllowedEdge n hn φ τ S true e → AllowedEdge n hn φ τ S false e → False := by
  have hmod_succ : ∀ i : Fin (2 * n), (i.1 + 1) % (2 * n) = if i.1 + 1 = 2 * n then 0 else i.1 + 1 := by
    intro i; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  intro ht hf
  rcases ht with ⟨i, hiS, rfl⟩ | ⟨i, rfl⟩ | ⟨u, lyr₁, huS, rfl⟩
  · rcases hf with ⟨j, hjS, heq⟩ | ⟨j, heq⟩ | ⟨w, lyr₂, hwS, heq⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hij : i = j := φ.injective (congrArg Prod.fst h1)
        subst hij
        tauto
      · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd h1
        exact zero_ne_one_fin2 h01
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
        exact zero_ne_one_fin2 h01
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
        exact zero_ne_one_fin2 h01
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
        exact zero_ne_one_fin2 h01
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
        exact zero_ne_one_fin2 h01
  · rcases hf with ⟨j, _hjS, heq⟩ | ⟨j, heq⟩ | ⟨w, lyr₂, _hwS, heq⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)
        exact zero_ne_one_fin2 h01
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h2).symm.trans (congrArg Prod.snd h1)
        exact zero_ne_one_fin2 h01
    · rw [Sym2.eq_iff] at heq
      have hlyr_ne : ∀ k : ℕ, layer₂ false k ≠ layer₂ true k := by
        intro k
        have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hk with h | h <;> simp [layer₂, h]
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hij : i = j := φ.injective (congrArg Prod.fst h1)
        subst hij
        exact hlyr_ne i.1 (congrArg Prod.snd h1)
      · have hij' : i.1 = (j.1 + 1) % (2 * n) := congrArg Fin.val (φ.injective (congrArg Prod.fst h1))
        have hji' : (i.1 + 1) % (2 * n) = j.1 := congrArg Fin.val (φ.injective (congrArg Prod.fst h2))
        rw [hmod_succ j] at hij'
        rw [hmod_succ i] at hji'
        split_ifs at hij' hji' <;> omega
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hiu : i = w := φ.injective (congrArg Prod.fst h1)
        have h2' : (⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin (2 * n)) = τ w :=
          φ.injective (congrArg Prod.fst h2)
        subst hiu
        exact (hτ i).2.2.1 (congrArg Fin.val h2').symm
      · have hit : i = τ w := φ.injective (congrArg Prod.fst h1)
        have h2' : (⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin (2 * n)) = w :=
          φ.injective (congrArg Prod.fst h2)
        subst hit
        exact (hτ w).2.2.2 (congrArg Fin.val h2').symm
  · rcases hf with ⟨j, _hjS, heq⟩ | ⟨j, heq⟩ | ⟨w, lyr₂, hwS, heq⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)
        exact zero_ne_one_fin2 h01
      · have h01 : (0 : Fin 2) = 1 := (congrArg Prod.snd h2).symm.trans (congrArg Prod.snd h1)
        exact zero_ne_one_fin2 h01
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have huj : u = j := φ.injective (congrArg Prod.fst h1)
        have h2' : τ u = ⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :=
          φ.injective (congrArg Prod.fst h2)
        subst huj
        exact (hτ u).2.2.1 (congrArg Fin.val h2')
      · have huj : τ u = j := φ.injective (congrArg Prod.fst h2)
        have h1' : u = ⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :=
          φ.injective (congrArg Prod.fst h1)
        subst huj
        exact (hτ u).2.2.2 (congrArg Fin.val h1')
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have huw : u = w := φ.injective (congrArg Prod.fst h1)
        subst huw
        tauto
      · have hut : u = τ w := φ.injective (congrArg Prod.fst h1)
        subst hut
        have hw_mem : w ∈ S := (hS w).mpr (huS.mpr rfl)
        tauto

private def AdjChain {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: zs => R x y ∧ AdjChain R (y :: zs)

private theorem adjChain_append {α : Type} {R : α → α → Prop}
    {xs ys : List α} (hxs : xs ≠ []) (hys : ys ≠ [])
    (hc₁ : AdjChain R xs) (hc₂ : AdjChain R ys)
    (hmid : R (xs.getLast hxs) (ys.head hys)) :
    AdjChain R (xs ++ ys) := by
  induction xs with
  | nil => contradiction
  | cons _ tl ih =>
    cases tl with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons _ _ =>
        simpa [AdjChain] using ⟨hmid, hc₂⟩
    | cons x₂ xtl =>
      simp only [List.cons_append, AdjChain] at hc₁ ⊢
      refine ⟨hc₁.1, ih (List.cons_ne_nil x₂ xtl) hc₁.2 ?_⟩
      simpa using hmid

private theorem adjChain_reverse {α : Type} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) :
    ∀ {xs : List α}, AdjChain R xs → AdjChain R xs.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: zs, ⟨hxy, htl⟩ => by
    have hne : (y :: zs).reverse ≠ [] := by simp
    have hlast : (y :: zs).reverse.getLast hne = y := by simp
    rw [List.reverse_cons]
    exact adjChain_append hne (List.cons_ne_nil x []) (adjChain_reverse hsym htl) trivial
      (by rw [hlast]; exact hsym x y hxy)

private def chainCycleWalk {W : Type} {H : SimpleGraph W} {P : Sym2 W → Prop} (z : W) :
    ∀ (x : W) (tl : List W),
      AdjChain (fun a b => H.Adj a b ∧ P s(a, b)) (x :: tl) →
      (H.Adj ((x :: tl).getLast (List.cons_ne_nil x tl)) z ∧
        P s((x :: tl).getLast (List.cons_ne_nil x tl), z)) →
      H.Walk x z
  | _, [], _, hlast => Walk.cons hlast.1 Walk.nil
  | _, y :: zs, hc, hlast =>
    Walk.cons hc.1.1 (chainCycleWalk z y zs hc.2 hlast)

private theorem chainCycleWalk_support {W : Type} {H : SimpleGraph W} {P : Sym2 W → Prop} (z : W) :
    ∀ (x : W) (tl : List W)
      (hc : AdjChain (fun a b => H.Adj a b ∧ P s(a, b)) (x :: tl))
      (hlast : H.Adj ((x :: tl).getLast (List.cons_ne_nil x tl)) z ∧
        P s((x :: tl).getLast (List.cons_ne_nil x tl), z)),
      (chainCycleWalk z x tl hc hlast).support = (x :: tl) ++ [z]
  | _, [], _, _ => rfl
  | _, y :: zs, hc, hlast => by
    unfold chainCycleWalk
    rw [Walk.support_cons, chainCycleWalk_support z y zs hc.2 hlast]
    rfl

private theorem chainCycleWalk_edges {W : Type} {H : SimpleGraph W} {P : Sym2 W → Prop} (z : W) :
    ∀ (x : W) (tl : List W)
      (hc : AdjChain (fun a b => H.Adj a b ∧ P s(a, b)) (x :: tl))
      (hlast : H.Adj ((x :: tl).getLast (List.cons_ne_nil x tl)) z ∧
        P s((x :: tl).getLast (List.cons_ne_nil x tl), z))
      (e : Sym2 W), e ∈ (chainCycleWalk z x tl hc hlast).edges → P e
  | x, [], _, hlast, e, he => by
    change e ∈ [s(x, z)] at he
    rw [List.mem_singleton] at he
    rw [he]
    exact hlast.2
  | _, y :: zs, hc, hlast, e, he => by
    unfold chainCycleWalk at he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact hc.1.2
    · exact chainCycleWalk_edges z y zs hc.2 hlast e hrest

private theorem ham_cycle_of_chain_list {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (P : Sym2 W → Prop) (L : List W)
    (hcard : Fintype.card W = L.length) (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hne : L ≠ [])
    (hc : AdjChain (fun x y => H.Adj x y ∧ P s(x, y)) L)
    (hwrap : H.Adj (L.getLast hne) (L.head hne) ∧ P s(L.getLast hne, L.head hne)) :
    ∃ (x : W) (w : H.Walk x x), w.IsHamiltonianCycle ∧ ∀ e ∈ w.edges, P e := by
  rcases L with _ | ⟨hd, tl⟩
  · contradiction
  · let w : H.Walk hd hd := chainCycleWalk hd hd tl hc hwrap
    refine ⟨hd, w, ?_, ?_⟩
    · have hsup : w.support = (hd :: tl) ++ [hd] := chainCycleWalk_support hd hd tl hc hwrap
      have hw_len : w.length = (hd :: tl).length := by
        have hsl : w.support.length = (hd :: tl).length + 1 := by rw [hsup, List.length_append, List.length_singleton]
        have hsl2 : w.support.length = w.length + 1 := Walk.length_support w
        omega
      have hw_not_nil : ¬ w.Nil := by
        rw [Walk.not_nil_iff_lt_length]
        omega
      have htail_nodup : w.tail.support.Nodup := by
        rw [Walk.support_tail_of_not_nil w hw_not_nil, hsup]
        simp only [List.cons_append, List.tail_cons]
        rw [List.nodup_cons] at hnodup
        rw [List.nodup_append]
        refine ⟨hnodup.2, List.nodup_singleton hd, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hnodup.1 ha
      have hw_cyc : w.IsCycle :=
        Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' htail_nodup, by omega⟩
      exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hw_cyc, hw_len.trans hcard.symm⟩
    · intro e he
      exact chainCycleWalk_edges hd hd tl hc hwrap e he

private theorem top_fin2_degree (b : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree b = 1 := by
  fin_cases b <;> decide

private theorem prism_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (φ : Fin (2 * n) ≃ V) (hr : G.IsRegularOfDegree 3) :
    let H := G □ (⊤ : SimpleGraph (Fin 2))
    ∀ [DecidableRel H.Adj], H.edgeFinset.card = 8 * n := by
  intro H _
  have hcardV : Fintype.card V = 2 * n := (Fintype.card_congr φ).symm.trans (Fintype.card_fin (2 * n))
  have hdegH : ∀ (x : V × Fin 2) (inst : Fintype (H.neighborSet x)), @SimpleGraph.degree _ H x inst = 4 := by
    intro x inst
    let _ : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := inferInstance
    have hd2 : (⊤ : SimpleGraph (Fin 2)).degree x.2 = 1 := top_fin2_degree x.2
    have hdbox : @SimpleGraph.degree _ H x inst =
        G.degree x.1 + (⊤ : SimpleGraph (Fin 2)).degree x.2 := degree_boxProd x
    have hgx : G.degree x.1 = 3 := hr x.1
    omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [hdegH, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hcardW : Fintype.card (V × Fin 2) = 4 * n := by
    rw [Fintype.card_prod, hcardV, Fintype.card_fin]
    omega
  omega

private theorem decomp_of_disjoint_cycles {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (φ : Fin (2 * n) ≃ V) (hr : G.IsRegularOfDegree 3)
    {x y : V × Fin 2}
    (a : (G □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
    (b : (G □ (⊤ : SimpleGraph (Fin 2))).Walk y y)
    (ha : a.IsHamiltonianCycle) (hb : b.IsHamiltonianCycle)
    (hdisj : ∀ e, e ∈ a.edges → e ∈ b.edges → False) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  let H := G □ (⊤ : SimpleGraph (Fin 2))
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hcardV : Fintype.card V = 2 * n := (Fintype.card_congr φ).symm.trans (Fintype.card_fin (2 * n))
  have hcardW : Fintype.card (V × Fin 2) = 4 * n := by
    rw [Fintype.card_prod, hcardV, Fintype.card_fin]
    omega
  have ha_card : a.edges.toFinset.card = 4 * n := by
    rw [List.toFinset_card_of_nodup ha.isCycle.edges_nodup, Walk.length_edges, ha.length_eq, hcardW]
  have hb_card : b.edges.toFinset.card = 4 * n := by
    rw [List.toFinset_card_of_nodup hb.isCycle.edges_nodup, Walk.length_edges, hb.length_eq, hcardW]
  have hfin_disj : Disjoint a.edges.toFinset b.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e hea heb
    exact hdisj e (List.mem_toFinset.mp hea) (List.mem_toFinset.mp heb)
  have hsub : a.edges.toFinset ∪ b.edges.toFinset ⊆ H.edgeFinset := by
    intro e he
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he
    rw [mem_edgeFinset]
    rcases he with h | h
    · exact a.edges_subset_edgeSet h
    · exact b.edges_subset_edgeSet h
  have hcardH : H.edgeFinset.card = 8 * n := prism_edgeFinset_card G n φ hr
  have hunion_eq : a.edges.toFinset ∪ b.edges.toFinset = H.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_union_of_disjoint hfin_disj, ha_card, hb_card, hcardH]
    omega
  refine ⟨x, y, a, b, ha, hb, fun e he => ?_⟩
  constructor
  · intro hea heb
    exact hdisj e hea heb
  · intro hneb
    have he_fin : e ∈ H.edgeFinset := mem_edgeFinset.mpr he
    rw [← hunion_eq, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he_fin
    exact he_fin.resolve_right hneb

private theorem head_append_left {α : Type} {xs ys : List α} (hxs : xs ≠ []) :
    (xs ++ ys).head (List.append_ne_nil_of_left_ne_nil hxs ys) = xs.head hxs := by
  cases xs with
  | nil => contradiction
  | cons _ _ => rfl

private theorem getLast_append_right {α : Type} {xs ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast (List.append_ne_nil_of_right_ne_nil xs hys) = ys.getLast hys := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    have hne : tl ++ ys ≠ [] := List.append_ne_nil_of_right_ne_nil tl hys
    simp [List.cons_append, List.getLast_cons hne, ih]

private def canonSeg {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool)
    (lo hi : ℕ) (hhi : hi ≤ 2 * n) : List (V × Fin 2) :=
  if h : lo < hi then
    [v₁ φ (!b) ⟨lo, Nat.lt_of_lt_of_le h hhi⟩, v₂ φ (!b) ⟨lo, Nat.lt_of_lt_of_le h hhi⟩] ++
      canonSeg φ b (lo + 1) hi hhi
  else []
termination_by hi - lo

private theorem canonSeg_eq_nil {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool)
    {lo hi : ℕ} (hle : hi ≤ lo) (hhi : hi ≤ 2 * n) :
    canonSeg φ b lo hi hhi = [] := by
  unfold canonSeg
  exact dif_neg (by omega)

private theorem canonSeg_cons {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool)
    {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ 2 * n) :
    canonSeg φ b lo hi hhi =
      [v₁ φ (!b) ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩, v₂ φ (!b) ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩] ++
        canonSeg φ b (lo + 1) hi hhi := by
  conv_lhs => unfold canonSeg
  exact dif_pos hlt

private theorem canonSeg_split {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool) :
    ∀ (d lo mid hi : ℕ), mid - lo = d → lo ≤ mid → ∀ (h2 : mid ≤ hi) (hhi : hi ≤ 2 * n),
      canonSeg φ b lo hi hhi = canonSeg φ b lo mid (le_trans h2 hhi) ++ canonSeg φ b mid hi hhi
  | 0, lo, mid, hi, hd, _h1, h2, hhi => by
    have heq : lo = mid := by omega
    subst heq
    rw [canonSeg_eq_nil φ b (le_refl lo) (le_trans h2 hhi), List.nil_append]
  | d + 1, lo, mid, hi, hd, _h1, h2, hhi => by
    have hlt1 : lo < mid := by omega
    have hlt2 : lo < hi := Nat.lt_of_lt_of_le hlt1 h2
    rw [canonSeg_cons φ b hlt2 hhi, canonSeg_cons φ b hlt1 (le_trans h2 hhi), List.append_assoc]
    rw [canonSeg_split φ b d (lo + 1) mid hi (by omega) (by omega) h2 hhi]

private theorem canonSeg_length {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool) :
    ∀ (d lo hi : ℕ), hi - lo = d → ∀ (hhi : hi ≤ 2 * n),
      (canonSeg φ b lo hi hhi).length = 2 * (hi - lo)
  | 0, lo, hi, hd, hhi => by
    have hle : hi ≤ lo := by omega
    rw [canonSeg_eq_nil φ b hle hhi, List.length_nil]
    omega
  | d + 1, lo, hi, hd, hhi => by
    have hlt : lo < hi := by omega
    rw [canonSeg_cons φ b hlt hhi, List.length_append, canonSeg_length φ b d (lo + 1) hi (by omega) hhi]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem canonSeg_mem_bounds {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool) :
    ∀ (d lo hi : ℕ), hi - lo = d → ∀ (hhi : hi ≤ 2 * n) (x : V × Fin 2),
      x ∈ canonSeg φ b lo hi hhi → lo ≤ (φ.symm x.1).1 ∧ (φ.symm x.1).1 < hi
  | 0, lo, hi, _hd, hhi, x, hx => by
    rw [canonSeg_eq_nil φ b (by omega) hhi] at hx
    simp at hx
  | d + 1, lo, hi, _hd, hhi, x, hx => by
    have hlt : lo < hi := by omega
    rw [canonSeg_cons φ b hlt hhi, List.mem_append] at hx
    rcases hx with hhead | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl
      · simp [v₁, hlt]
      · simp [v₂, hlt]
    · have ih := canonSeg_mem_bounds φ b d (lo + 1) hi (by omega) hhi x htail
      omega

private theorem canonSeg_nodup {V : Type} [DecidableEq V] {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool) :
    ∀ (d lo hi : ℕ), hi - lo = d → ∀ (hhi : hi ≤ 2 * n),
      (canonSeg φ b lo hi hhi).Nodup
  | 0, lo, hi, _hd, hhi => by
    rw [canonSeg_eq_nil φ b (by omega) hhi]
    exact List.nodup_nil
  | d + 1, lo, hi, _hd, hhi => by
    have hlt : lo < hi := by omega
    rw [canonSeg_cons φ b hlt hhi, List.nodup_append]
    refine ⟨?_, canonSeg_nodup φ b d (lo + 1) hi (by omega) hhi, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, and_true]
      intro heq
      exact layer₁_ne_layer₂ (!b) lo (congrArg Prod.snd heq)
    · intro x hx y hy hxy
      subst hxy
      have hbnd := canonSeg_mem_bounds φ b d (lo + 1) hi (by omega) hhi x hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [v₁, v₂] at hbnd

private theorem perm_reorder_321 {α : Type} {X Y Z A B C : List α}
    (hx : X.Perm A) (hy : Y.Perm B) (hz : Z.Perm C) :
    (Z ++ Y ++ X).Perm (A ++ B ++ C) := by
  have h1 : (Z ++ Y ++ X).Perm (X ++ (Z ++ Y)) := List.perm_append_comm
  have h2 : (X ++ (Z ++ Y)).Perm (X ++ (Y ++ Z)) := List.Perm.append_left X List.perm_append_comm
  have h3 : (X ++ Y ++ Z).Perm (A ++ B ++ C) := (hx.append hy).append hz
  rw [List.append_assoc] at h3
  exact h1.trans (h2.trans h3)

private theorem perm_reorder_312 {α : Type} {X Y Z A B C : List α}
    (hx : X.Perm A) (hy : Y.Perm B) (hz : Z.Perm C) :
    (Z ++ X ++ Y).Perm (A ++ B ++ C) := by
  have h1 : (Z ++ (X ++ Y)).Perm ((X ++ Y) ++ Z) := List.perm_append_comm
  rw [← List.append_assoc] at h1
  exact h1.trans ((hx.append hy).append hz)

private theorem perm_reorder_231 {α : Type} {X Y Z A B C : List α}
    (hx : X.Perm A) (hy : Y.Perm B) (hz : Z.Perm C) :
    (Y ++ Z ++ X).Perm (A ++ B ++ C) := by
  have h1 : ((Y ++ Z) ++ X).Perm (X ++ (Y ++ Z)) := List.perm_append_comm
  have h2 : (X ++ Y ++ Z).Perm (A ++ B ++ C) := (hx.append hy).append hz
  rw [List.append_assoc] at h2
  exact h1.trans h2

-- Section 5: SegSpec, interval closure, fuel-indexed buildSeg, and OMA.solution

private def SegSpec {V : Type} {n : ℕ} (R : (V × Fin 2) → (V × Fin 2) → Prop)
    (φ : Fin (2 * n) ≃ V) (b : Bool) (lo hi : ℕ) (hhi : hi ≤ 2 * n)
    (L : List (V × Fin 2)) : Prop :=
  L.Perm (canonSeg φ b lo hi hhi) ∧
  ∀ hlt : lo < hi, ∃ hne : L ≠ [],
    L.head hne = v₁ φ (!b) ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ ∧
    L.getLast hne = v₂ φ (!b) ⟨hi - 1, by omega⟩ ∧
    AdjChain R L

private theorem bridge_spec {V : Type} {n : ℕ} {R : (V × Fin 2) → (V × Fin 2) → Prop}
    {φ : Fin (2 * n) ≃ V} {b : Bool}
    (hstep : ∀ (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n), R (v₂ φ (!b) i) (v₁ φ (!b) ⟨i.1 + 1, hi⟩))
    (p q : Fin (2 * n)) (hpq : p.1 < q.1)
    {M : List (V × Fin 2)} (hM : SegSpec R φ b (p.1 + 1) q.1 (le_of_lt q.2) M) :
    let B := [v₂ φ (!b) p] ++ M ++ [v₁ φ (!b) q]
    B.Perm ([v₂ φ (!b) p] ++ canonSeg φ b (p.1 + 1) q.1 (le_of_lt q.2) ++ [v₁ φ (!b) q]) ∧
    ∃ hne : B ≠ [], B.head hne = v₂ φ (!b) p ∧ B.getLast hne = v₁ φ (!b) q ∧ AdjChain R B := by
  intro B
  have hperm : B.Perm ([v₂ φ (!b) p] ++ canonSeg φ b (p.1 + 1) q.1 (le_of_lt q.2) ++ [v₁ φ (!b) q]) :=
    ((List.Perm.refl [v₂ φ (!b) p]).append hM.1).append (List.Perm.refl [v₁ φ (!b) q])
  have hne : B ≠ [] := by simp [B]
  have hhd : B.head hne = v₂ φ (!b) p := by simp [B]
  have hlst : B.getLast hne = v₁ φ (!b) q := by
    simp [B, getLast_append_right (List.cons_ne_nil (v₁ φ (!b) q) [])]
  refine ⟨hperm, hne, hhd, hlst, ?_⟩
  by_cases h1 : p.1 + 1 < q.1
  · obtain ⟨hMne, hMhd, hMlst, hMch⟩ := hM.2 h1
    have hLne : [v₂ φ (!b) p] ++ M ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ []) M
    have hLch : AdjChain R ([v₂ φ (!b) p] ++ M) := by
      apply adjChain_append (List.cons_ne_nil _ []) hMne trivial hMch
      rw [hMhd]
      exact hstep p (Nat.lt_trans h1 q.2)
    have hLlst : ([v₂ φ (!b) p] ++ M).getLast hLne = v₂ φ (!b) ⟨q.1 - 1, by omega⟩ := by
      rw [getLast_append_right hMne, hMlst]
    dsimp [B]
    apply adjChain_append hLne (List.cons_ne_nil _ []) hLch trivial
    rw [hLlst]
    have hq_eq : (⟨(q.1 - 1) + 1, by omega⟩ : Fin (2 * n)) = q := by ext; dsimp; omega
    have hst := hstep ⟨q.1 - 1, by omega⟩ (by dsimp; omega)
    dsimp at hst
    rwa [hq_eq] at hst
  · have heq : p.1 + 1 = q.1 := by omega
    have hcnil : canonSeg φ b (p.1 + 1) q.1 (le_of_lt q.2) = [] :=
      canonSeg_eq_nil φ b (by omega) (le_of_lt q.2)
    have hMnil : M = [] := (List.Perm.nil_eq (hM.1.trans (by rw [hcnil])).symm).symm
    subst hMnil
    have hq_eq : (⟨p.1 + 1, by omega⟩ : Fin (2 * n)) = q := by ext; exact heq
    have hst := hstep p (by omega)
    rw [hq_eq] at hst
    simpa [B, AdjChain] using hst

private theorem rev_chain_spec {α : Type} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x)
    {B C : List α} {x y : α}
    (hperm : B.Perm C) (hne : B ≠ []) (hhd : B.head hne = x) (hlst : B.getLast hne = y)
    (hch : AdjChain R B) :
    B.reverse.Perm C ∧ ∃ hne' : B.reverse ≠ [],
      B.reverse.head hne' = y ∧ B.reverse.getLast hne' = x ∧ AdjChain R B.reverse := by
  have hne' : B.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  refine ⟨(List.reverse_perm B).trans hperm, hne', ?_, ?_, adjChain_reverse hsym hch⟩
  · rw [List.head_reverse]; exact hlst
  · rw [List.getLast_reverse]; exact hhd

private theorem block1_chain {α : Type} {R : α → α → Prop}
    (x y : α) {X : List α} (hX : X ≠ []) (hcX : AdjChain R X)
    (h1 : R x (X.head hX)) (h2 : R (X.getLast hX) y) :
    ∃ hne : ([x] ++ X ++ [y]) ≠ [],
      ([x] ++ X ++ [y]).head hne = x ∧ ([x] ++ X ++ [y]).getLast hne = y ∧
      AdjChain R ([x] ++ X ++ [y]) := by
  have hne1 : [x] ++ X ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil x []) X
  have hc1 : AdjChain R ([x] ++ X) := adjChain_append (List.cons_ne_nil x []) hX trivial hcX h1
  have hlst1 : ([x] ++ X).getLast hne1 = X.getLast hX := getLast_append_right hX
  have hne2 : [x] ++ X ++ [y] ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 [y]
  refine ⟨hne2, rfl, getLast_append_right (List.cons_ne_nil y []), ?_⟩
  apply adjChain_append hne1 (List.cons_ne_nil y []) hc1 trivial
  rw [hlst1]; exact h2

private theorem block3_chain {α : Type} {R : α → α → Prop}
    (x y : α) {X Y Z : List α}
    (hX : X ≠ []) (hY : Y ≠ []) (hZ : Z ≠ [])
    (hcX : AdjChain R X) (hcY : AdjChain R Y) (hcZ : AdjChain R Z)
    (h1 : R x (X.head hX)) (h2 : R (X.getLast hX) (Y.head hY))
    (h3 : R (Y.getLast hY) (Z.head hZ)) (h4 : R (Z.getLast hZ) y) :
    ∃ hne : ([x] ++ X ++ Y ++ Z ++ [y]) ≠ [],
      ([x] ++ X ++ Y ++ Z ++ [y]).head hne = x ∧
      ([x] ++ X ++ Y ++ Z ++ [y]).getLast hne = y ∧
      AdjChain R ([x] ++ X ++ Y ++ Z ++ [y]) := by
  have hXY : X ++ Y ≠ [] := List.append_ne_nil_of_left_ne_nil hX Y
  have hcXY : AdjChain R (X ++ Y) := adjChain_append hX hY hcX hcY h2
  have hhdXY : (X ++ Y).head hXY = X.head hX := head_append_left hX
  have hlstXY : (X ++ Y).getLast hXY = Y.getLast hY := getLast_append_right hY
  have hXYZ : X ++ Y ++ Z ≠ [] := List.append_ne_nil_of_left_ne_nil hXY Z
  have hcXYZ : AdjChain R (X ++ Y ++ Z) :=
    adjChain_append hXY hZ hcXY hcZ (by rw [hlstXY]; exact h3)
  have hhdXYZ : (X ++ Y ++ Z).head hXYZ = X.head hX := by rw [head_append_left hXY, hhdXY]
  have hlstXYZ : (X ++ Y ++ Z).getLast hXYZ = Z.getLast hZ := getLast_append_right hZ
  obtain ⟨hne, hhd, hlst, hch⟩ := block1_chain x y hXYZ hcXYZ (by rw [hhdXYZ]; exact h1) (by rw [hlstXYZ]; exact h4)
  have heq : [x] ++ (X ++ Y ++ Z) ++ [y] = [x] ++ X ++ Y ++ Z ++ [y] := by simp [List.append_assoc]
  rw [← heq]
  exact ⟨hne, hhd, hlst, hch⟩

private theorem append_tail_spec {V : Type} {n : ℕ} {R : (V × Fin 2) → (V × Fin 2) → Prop}
    {φ : Fin (2 * n) ≃ V} {b : Bool}
    (hstep : ∀ (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n), R (v₂ φ (!b) i) (v₁ φ (!b) ⟨i.1 + 1, hi⟩))
    {lo mid hi : ℕ} (hlt1 : lo < mid) (hle2 : mid ≤ hi) (hhi : hi ≤ 2 * n)
    {blk rest : List (V × Fin 2)}
    (hblk_perm : blk.Perm (canonSeg φ b lo mid (le_trans hle2 hhi)))
    (hblk_ne : blk ≠ [])
    (hblk_hd : blk.head hblk_ne = v₁ φ (!b) ⟨lo, Nat.lt_of_lt_of_le hlt1 (le_trans hle2 hhi)⟩)
    (hblk_lst : blk.getLast hblk_ne = v₂ φ (!b) ⟨mid - 1, by omega⟩)
    (hblk_ch : AdjChain R blk)
    (hrest : SegSpec R φ b mid hi hhi rest) :
    SegSpec R φ b lo hi hhi (blk ++ rest) := by
  refine ⟨?_, fun _hlt => ?_⟩
  · rw [canonSeg_split φ b (mid - lo) lo mid hi rfl (le_of_lt hlt1) hle2 hhi]
    exact hblk_perm.append hrest.1
  · have hne : blk ++ rest ≠ [] := List.append_ne_nil_of_left_ne_nil hblk_ne rest
    refine ⟨hne, ?_, ?_, ?_⟩
    · rw [head_append_left hblk_ne, hblk_hd]
    · by_cases hmid : mid < hi
      · obtain ⟨hr_ne, _, hr_lst, _⟩ := hrest.2 hmid
        rw [getLast_append_right hr_ne, hr_lst]
      · have heq : mid = hi := by omega
        subst heq
        have hcnil : canonSeg φ b mid mid hhi = [] := canonSeg_eq_nil φ b (le_refl mid) hhi
        have hrnil : rest = [] := (List.Perm.nil_eq (hrest.1.trans (by rw [hcnil])).symm).symm
        subst hrnil
        simpa using hblk_lst
    · by_cases hmid : mid < hi
      · obtain ⟨hr_ne, hr_hd, _, hr_ch⟩ := hrest.2 hmid
        apply adjChain_append hblk_ne hr_ne hblk_ch hr_ch
        rw [hblk_lst, hr_hd]
        have hst := hstep ⟨mid - 1, by omega⟩ (by dsimp; omega)
        have h_eq : (⟨(mid - 1) + 1, by omega⟩ : Fin (2 * n)) = ⟨mid, Nat.lt_of_lt_of_le hmid hhi⟩ := by
          ext; dsimp; omega
        dsimp at hst
        rwa [h_eq] at hst
      · have heq : mid = hi := by omega
        subst heq
        have hcnil : canonSeg φ b mid mid hhi = [] := canonSeg_eq_nil φ b (le_refl mid) hhi
        have hrnil : rest = [] := (List.Perm.nil_eq (hrest.1.trans (by rw [hcnil])).symm).symm
        subst hrnil
        simpa using hblk_ch

private def Crosses {k : ℕ} (τ : Fin k → Fin k) (u c : Fin k) : Prop :=
  (u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)

private instance {k : ℕ} (τ : Fin k → Fin k) (u c : Fin k) : Decidable (Crosses τ u c) := by
  unfold Crosses; infer_instance

private theorem crosses_symm {k : ℕ} {τ : Fin k → Fin k} {u c : Fin k}
    (h : Crosses τ u c) : Crosses τ c u := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

private def IsClosed {k : ℕ} (S : Finset (Fin k)) (τ : Fin k → Fin k) (b : Bool)
    (lo hi : ℕ) : Prop :=
  ∀ x : Fin k, (x ∈ S ↔ b = true) → ((lo ≤ x.1 ∧ x.1 < hi) ↔ (lo ≤ (τ x).1 ∧ (τ x).1 < hi))

private noncomputable def buildSeg {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V)
    (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n))) (b : Bool) :
    ℕ → ∀ (_lo hi : ℕ), hi ≤ 2 * n → List (V × Fin 2)
  | 0, _, _, _ => []
  | fuel + 1, lo, hi, hhi =>
    if hlt : lo < hi then
      let u : Fin (2 * n) := ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩
      if _hu : (u ∈ S ↔ b = true) then
        let w := τ u
        if hw : lo < w.1 ∧ w.1 < hi then
          if hex : ∃ c : Fin (2 * n), (c ∈ S ↔ b = true) ∧ c < τ c ∧ Crosses τ u c then
            let c := Classical.choose hex
            let d := τ c
            if hord : lo < c.1 ∧ c.1 < w.1 ∧ w.1 < d.1 ∧ d.1 < hi then
              let M₁ := buildSeg φ τ S b fuel (lo + 1) c.1 (by omega)
              let M₂ := buildSeg φ τ S b fuel (c.1 + 1) w.1 (by omega)
              let M₃ := buildSeg φ τ S b fuel (w.1 + 1) d.1 (by omega)
              let S₁ := [v₂ φ (!b) u] ++ M₁ ++ [v₁ φ (!b) c]
              let S₂ := [v₂ φ (!b) c] ++ M₂ ++ [v₁ φ (!b) w]
              let S₃ := [v₂ φ (!b) w] ++ M₃ ++ [v₁ φ (!b) d]
              let blk :=
                if u.1 % 2 ≠ w.1 % 2 ∧ c.1 % 2 ≠ d.1 % 2 then
                  [v₁ φ (!b) u] ++ S₃ ++ S₂ ++ S₁ ++ [v₂ φ (!b) d]
                else if u.1 % 2 ≠ w.1 % 2 then
                  [v₁ φ (!b) u] ++ S₃ ++ S₁.reverse ++ S₂.reverse ++ [v₂ φ (!b) d]
                else
                  [v₁ φ (!b) u] ++ S₂.reverse ++ S₃.reverse ++ S₁ ++ [v₂ φ (!b) d]
              blk ++ buildSeg φ τ S b fuel (d.1 + 1) hi hhi
            else []
          else
            let M := buildSeg φ τ S b fuel (lo + 1) w.1 (by omega)
            let Sm := [v₂ φ (!b) u] ++ M ++ [v₁ φ (!b) w]
            ([v₁ φ (!b) u] ++ Sm.reverse ++ [v₂ φ (!b) w]) ++
              buildSeg φ τ S b fuel (w.1 + 1) hi hhi
        else []
      else
        [v₁ φ (!b) u, v₂ φ (!b) u] ++ buildSeg φ τ S b fuel (lo + 1) hi hhi
    else []

-- Section 6: Closure lemmas, buildSeg_spec, and OMA.solution

private theorem closed_root {k : ℕ} (S : Finset (Fin k)) (τ : Fin k → Fin k) (b : Bool) :
    IsClosed S τ b 0 k := by
  intro x _
  exact ⟨fun _ => ⟨Nat.zero_le _, (τ x).2⟩, fun _ => ⟨Nat.zero_le _, x.2⟩⟩

private theorem closed_skip {k : ℕ} {S : Finset (Fin k)} {τ : Fin k → Fin k} {b : Bool}
    (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    {lo hi : ℕ} (hlo : lo < k)
    (hcl : IsClosed S τ b lo hi)
    (hu : ¬(⟨lo, hlo⟩ ∈ S ↔ b = true)) :
    IsClosed S τ b (lo + 1) hi := by
  intro x hx
  have hx_ne : x.1 ≠ lo := by
    intro heq
    have hx_eq : x = ⟨lo, hlo⟩ := Fin.ext heq
    rw [hx_eq] at hx
    exact hu hx
  have htx_in : τ x ∈ S ↔ b = true := (hS x).symm.trans hx
  have htx_ne : (τ x).1 ≠ lo := by
    intro heq
    have htx_eq : τ x = ⟨lo, hlo⟩ := Fin.ext heq
    rw [htx_eq] at htx_in
    exact hu htx_in
  have h := hcl x hx
  omega

private theorem no_cross_any_of_no_cross_left {k : ℕ} {S : Finset (Fin k)} {τ : Fin k → Fin k}
    {b : Bool} (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    (hinv : ∀ i, τ (τ i) = i ∧ τ i ≠ i)
    {u : Fin k}
    (hno : ∀ c : Fin k, (c ∈ S ↔ b = true) → c < τ c → ¬Crosses τ u c)
    {x : Fin k} (hx : x ∈ S ↔ b = true) :
    ¬Crosses τ u x ∧ ¬Crosses τ u (τ x) := by
  have htx : τ x ∈ S ↔ b = true := (hS x).symm.trans hx
  have hne : τ x ≠ x := (hinv x).2
  rcases lt_trichotomy x (τ x) with hlt | heq | hgt
  · refine ⟨hno x hx hlt, ?_⟩
    intro hcr
    apply hno x hx hlt
    dsimp [Crosses] at hcr ⊢
    rw [hinv x |>.1] at hcr
    omega
  · exact absurd heq.symm hne
  · have hlt' : τ x < τ (τ x) := by rw [(hinv x).1]; exact hgt
    refine ⟨?_, hno (τ x) htx hlt'⟩
    intro hcr
    apply hno (τ x) htx hlt'
    dsimp [Crosses] at hcr ⊢
    rw [(hinv x).1]
    omega

private theorem closed_uncrossed {k : ℕ} {S : Finset (Fin k)} {τ : Fin k → Fin k} {b : Bool}
    (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    (hinv : ∀ i, τ (τ i) = i ∧ τ i ≠ i)
    {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ k)
    (hcl : IsClosed S τ b lo hi)
    (hu : (⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ : Fin k) ∈ S ↔ b = true)
    (hno : ∀ c : Fin k, (c ∈ S ↔ b = true) → c < τ c →
      ¬Crosses τ ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ c) :
    let u : Fin k := ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩
    let w := τ u
    (lo < w.1 ∧ w.1 < hi) ∧
    IsClosed S τ b (lo + 1) w.1 ∧
    IsClosed S τ b (w.1 + 1) hi := by
  intro u w
  have hw_in_range : lo ≤ w.1 ∧ w.1 < hi := (hcl u hu).mp ⟨le_refl lo, hlt⟩
  have hw_ne_u : w ≠ u := (hinv u).2
  have hw_val_ne : w.1 ≠ lo := fun h => hw_ne_u (Fin.ext h)
  have hlw : lo < w.1 := by omega
  have hwhi : w.1 < hi := hw_in_range.2
  have h_non_straddle : ∀ x : Fin k, (x ∈ S ↔ b = true) →
      x ≠ u → x ≠ w →
      ((lo + 1 ≤ x.1 ∧ x.1 < w.1) → (lo + 1 ≤ (τ x).1 ∧ (τ x).1 < w.1)) ∧
      ((w.1 + 1 ≤ x.1 ∧ x.1 < hi) → (w.1 + 1 ≤ (τ x).1 ∧ (τ x).1 < hi)) := by
    intro x hx hxu hxw
    have htx_ne_w : τ x ≠ w := fun h => hxu (by rw [← (hinv x).1, h, (hinv u).1])
    have htx_ne_u : τ x ≠ u := fun h => hxw (by rw [← (hinv x).1, h])
    have htx_val_ne_w : (τ x).1 ≠ w.1 := fun h => htx_ne_w (Fin.ext h)
    have htx_val_ne_u : (τ x).1 ≠ lo := fun h => htx_ne_u (Fin.ext h)
    obtain ⟨hnc1, hnc2⟩ := no_cross_any_of_no_cross_left hS hinv hno hx
    change ¬Crosses τ u x at hnc1
    change ¬Crosses τ u (τ x) at hnc2
    dsimp [Crosses] at hnc1 hnc2
    rw [(hinv x).1] at hnc2
    simp only [Fin.lt_def] at hnc1 hnc2
    have hclx := hcl x hx
    change (lo ≤ x.1 ∧ x.1 < hi) ↔ (lo ≤ (τ x).1 ∧ (τ x).1 < hi) at hclx
    have hu_val : u.1 = lo := rfl
    have hw_val : (τ u).1 = w.1 := rfl
    rw [hu_val, hw_val] at hnc1 hnc2
    omega
  refine ⟨⟨hlw, hwhi⟩, ?_, ?_⟩
  · intro x hx
    have htx : τ x ∈ S ↔ b = true := (hS x).symm.trans hx
    by_cases hxu : x = u
    · subst hxu; change (lo + 1 ≤ lo ∧ lo < w.1) ↔ (lo + 1 ≤ w.1 ∧ w.1 < w.1); omega
    · by_cases hxw : x = w
      · subst hxw
        have htw : τ w = u := (hinv u).1
        rw [htw]; change (lo + 1 ≤ w.1 ∧ w.1 < w.1) ↔ (lo + 1 ≤ lo ∧ lo < w.1); omega
      · have htxu : τ x ≠ u := fun h => hxw (by rw [← (hinv x).1, h])
        have htxw : τ x ≠ w := fun h => hxu (by rw [← (hinv x).1, h, (hinv u).1])
        constructor
        · exact (h_non_straddle x hx hxu hxw).1
        · intro h1
          have h2 := (h_non_straddle (τ x) htx htxu htxw).1 h1
          rwa [(hinv x).1] at h2
  · intro x hx
    have htx : τ x ∈ S ↔ b = true := (hS x).symm.trans hx
    by_cases hxu : x = u
    · subst hxu; change (w.1 + 1 ≤ lo ∧ lo < hi) ↔ (w.1 + 1 ≤ w.1 ∧ w.1 < hi); omega
    · by_cases hxw : x = w
      · subst hxw
        have htw : τ w = u := (hinv u).1
        rw [htw]; change (w.1 + 1 ≤ w.1 ∧ w.1 < hi) ↔ (w.1 + 1 ≤ lo ∧ lo < hi); omega
      · have htxu : τ x ≠ u := fun h => hxw (by rw [← (hinv x).1, h])
        have htxw : τ x ≠ w := fun h => hxu (by rw [← (hinv x).1, h, (hinv u).1])
        constructor
        · exact (h_non_straddle x hx hxu hxw).2
        · intro h1
          have h2 := (h_non_straddle (τ x) htx htxu htxw).2 h1
          rwa [(hinv x).1] at h2

private theorem closed_crossed {k : ℕ} {S : Finset (Fin k)} {τ : Fin k → Fin k} {b : Bool}
    (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    (hinv : ∀ i, τ (τ i) = i ∧ τ i ≠ i)
    {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ k)
    (hcl : IsClosed S τ b lo hi)
    (hu : (⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ : Fin k) ∈ S ↔ b = true)
    {c : Fin k} (hc : c ∈ S ↔ b = true) (hclt : c < τ c)
    (hcr : Crosses τ ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ c)
    (huniq_u : ∀ c₁ c₂ : Fin k, (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
      (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
      Crosses τ ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ c₁ →
      Crosses τ ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩ c₂ → c₁ = c₂)
    (huniq_c : ∀ c₁ c₂ : Fin k, (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
      (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
      Crosses τ c c₁ → Crosses τ c c₂ → c₁ = c₂) :
    let u : Fin k := ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩
    let w := τ u
    let d := τ c
    (lo < w.1 ∧ w.1 < hi) ∧
    (lo < c.1 ∧ c.1 < w.1 ∧ w.1 < d.1 ∧ d.1 < hi) ∧
    IsClosed S τ b (lo + 1) c.1 ∧
    IsClosed S τ b (c.1 + 1) w.1 ∧
    IsClosed S τ b (w.1 + 1) d.1 ∧
    IsClosed S τ b (d.1 + 1) hi := by
  intro u w d
  have hw_in : lo ≤ w.1 ∧ w.1 < hi := (hcl u hu).mp ⟨le_refl lo, hlt⟩
  have hw_ne_u : w ≠ u := (hinv u).2
  have hw_val_ne : w.1 ≠ lo := fun h => hw_ne_u (Fin.ext h)
  have hlw : lo < w.1 := by omega
  have hwhi : w.1 < hi := hw_in.2
  have hult : u < w := Fin.lt_def.mpr hlw
  have hd_in_S : d ∈ S ↔ b = true := (hS c).symm.trans hc
  have hu_v : u.1 = lo := rfl
  have hw_v : (τ u).1 = w.1 := rfl
  have hd_v : (τ c).1 = d.1 := rfl
  have hcr_u : Crosses τ u c := hcr
  have hord : lo < c.1 ∧ c.1 < w.1 ∧ w.1 < d.1 ∧ d.1 < hi := by
    rcases hcr_u with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [Fin.lt_def] at h1 h2 h3
      rw [hu_v] at h1
      rw [hw_v] at h2 h3
      rw [hd_v] at h3
      have hc_in_range : lo ≤ c.1 ∧ c.1 < hi := ⟨by omega, by omega⟩
      have hd_range : lo ≤ d.1 ∧ d.1 < hi := (hcl c hc).mp hc_in_range
      exact ⟨h1, h2, h3, hd_range.2⟩
    · simp only [Fin.lt_def] at h1 h2 h3
      rw [hu_v] at h1 h2
      rw [hd_v] at h2 h3
      rw [hw_v] at h3
      have hd_range : lo ≤ d.1 ∧ d.1 < hi := ⟨by omega, by omega⟩
      have hc_range : lo ≤ c.1 ∧ c.1 < hi := by
        have h := (hcl d hd_in_S).mp hd_range
        rwa [(hinv c).1] at h
      omega
  have h_no_other_cross : ∀ x : Fin k, (x ∈ S ↔ b = true) →
      x ≠ u → x ≠ w → x ≠ c → x ≠ d →
      ¬Crosses τ u x ∧ ¬Crosses τ c x := by
    intro x hx hxu hxw hxc hxd
    have htx : τ x ∈ S ↔ b = true := (hS x).symm.trans hx
    rcases lt_trichotomy x (τ x) with hxlt | hxeq | hxgt
    · refine ⟨fun hcru => hxc (huniq_u x c hx hxlt hc hclt hcru hcr),
              fun hcrc => hxu (huniq_c x u hx hxlt hu hult hcrc (crosses_symm hcr))⟩
    · exact absurd hxeq.symm (hinv x).2
    · have htxlt : τ x < τ (τ x) := by rw [(hinv x).1]; exact hxgt
      have htx_ne_c : τ x ≠ c := fun h => hxd (by rw [← (hinv x).1, h])
      have htx_ne_u : τ x ≠ u := fun h => hxw (by rw [← (hinv x).1, h])
      refine ⟨?_, ?_⟩
      · intro hcru
        have hcru' : Crosses τ u (τ x) := by
          dsimp [Crosses] at hcru ⊢; rw [(hinv x).1]; omega
        exact htx_ne_c (huniq_u (τ x) c htx htxlt hc hclt hcru' hcr)
      · intro hcrc
        have hcrc' : Crosses τ c (τ x) := by
          dsimp [Crosses] at hcrc ⊢; rw [(hinv x).1]; omega
        exact htx_ne_u (huniq_c (τ x) u htx htxlt hu hult hcrc' (crosses_symm hcr))
  have h_step : ∀ (p q : ℕ),
      ((p = lo + 1 ∧ q = c.1) ∨ (p = c.1 + 1 ∧ q = w.1) ∨
       (p = w.1 + 1 ∧ q = d.1) ∨ (p = d.1 + 1 ∧ q = hi)) →
      IsClosed S τ b p q := by
    intro p q hpq x hx
    have htx : τ x ∈ S ↔ b = true := (hS x).symm.trans hx
    have h_dir : ∀ y : Fin k, (y ∈ S ↔ b = true) → (p ≤ y.1 ∧ y.1 < q) → (p ≤ (τ y).1 ∧ (τ y).1 < q) := by
      intro y hy hypq
      have hyu : y ≠ u := fun h => by subst h; change p ≤ lo ∧ lo < q at hypq; omega
      have hyw : y ≠ w := fun h => by subst h; omega
      have hyc : y ≠ c := fun h => by subst h; omega
      have hyd : y ≠ d := fun h => by subst h; omega
      have htyu : τ y ≠ u := fun h => hyw (by rw [← (hinv y).1, h])
      have htyw : τ y ≠ w := fun h => hyu (by rw [← (hinv y).1, h, (hinv u).1])
      have htyc : τ y ≠ c := fun h => hyd (by rw [← (hinv y).1, h])
      have htyd : τ y ≠ d := fun h => hyc (by rw [← (hinv y).1, h, (hinv c).1])
      have hvy : y.1 ≠ lo ∧ y.1 ≠ w.1 ∧ y.1 ≠ c.1 ∧ y.1 ≠ d.1 :=
        ⟨fun h => hyu (Fin.ext h), fun h => hyw (Fin.ext h),
         fun h => hyc (Fin.ext h), fun h => hyd (Fin.ext h)⟩
      have hvty : (τ y).1 ≠ lo ∧ (τ y).1 ≠ w.1 ∧ (τ y).1 ≠ c.1 ∧ (τ y).1 ≠ d.1 :=
        ⟨fun h => htyu (Fin.ext h), fun h => htyw (Fin.ext h),
         fun h => htyc (Fin.ext h), fun h => htyd (Fin.ext h)⟩
      have hty_in : τ y ∈ S ↔ b = true := (hS y).symm.trans hy
      have ⟨hncu1, hncc1⟩ := h_no_other_cross y hy hyu hyw hyc hyd
      have ⟨hncu2, hncc2⟩ := h_no_other_cross (τ y) hty_in htyu htyw htyc htyd
      dsimp [Crosses] at hncu1 hncc1 hncu2 hncc2
      rw [(hinv y).1] at hncu2 hncc2
      simp only [Fin.lt_def] at hncu1 hncc1 hncu2 hncc2
      rw [hu_v, hw_v] at hncu1 hncu2
      rw [hd_v] at hncc1 hncc2
      have h_in_lo : lo ≤ y.1 ∧ y.1 < hi := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hcly : lo ≤ (τ y).1 ∧ (τ y).1 < hi := (hcl y hy).mp h_in_lo
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    constructor
    · exact h_dir x hx
    · intro h1
      have h2 := h_dir (τ x) htx h1
      rwa [(hinv x).1] at h2
  exact ⟨⟨hlw, hwhi⟩, hord,
    h_step _ _ (Or.inl ⟨rfl, rfl⟩),
    h_step _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    h_step _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    h_step _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

-- Section 7: Atomic R-step lemmas, buildSeg_spec, and theorem OMA.solution

private theorem canonSeg_block1_eq {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool)
    (u w : Fin (2 * n)) (huw : u.1 < w.1) :
    canonSeg φ b u.1 (w.1 + 1) (Nat.succ_le_of_lt w.2) =
      [v₁ φ (!b) u] ++
        ([v₂ φ (!b) u] ++ canonSeg φ b (u.1 + 1) w.1 (le_of_lt w.2) ++ [v₁ φ (!b) w]) ++
        [v₂ φ (!b) w] := by
  rw [canonSeg_split φ b (w.1 - u.1) u.1 w.1 (w.1 + 1) rfl (le_of_lt huw) (by omega) (Nat.succ_le_of_lt w.2)]
  rw [canonSeg_cons φ b huw (le_of_lt w.2)]
  rw [canonSeg_cons φ b (by omega : w.1 < w.1 + 1) (Nat.succ_le_of_lt w.2)]
  rw [canonSeg_eq_nil φ b (le_refl (w.1 + 1)) (Nat.succ_le_of_lt w.2)]
  have hu_eq : (⟨u.1, Nat.lt_of_lt_of_le huw (le_of_lt w.2)⟩ : Fin (2 * n)) = u := Fin.ext rfl
  have hw_eq : (⟨w.1, w.2⟩ : Fin (2 * n)) = w := Fin.ext rfl
  simp [hu_eq, hw_eq, List.append_assoc]

private theorem canonSeg_block3_eq {V : Type} {n : ℕ} (φ : Fin (2 * n) ≃ V) (b : Bool)
    (u c w d : Fin (2 * n)) (h1 : u.1 < c.1) (h2 : c.1 < w.1) (h3 : w.1 < d.1) :
    canonSeg φ b u.1 (d.1 + 1) (Nat.succ_le_of_lt d.2) =
      [v₁ φ (!b) u] ++
        ([v₂ φ (!b) u] ++ canonSeg φ b (u.1 + 1) c.1 (le_of_lt c.2) ++ [v₁ φ (!b) c]) ++
        ([v₂ φ (!b) c] ++ canonSeg φ b (c.1 + 1) w.1 (le_of_lt w.2) ++ [v₁ φ (!b) w]) ++
        ([v₂ φ (!b) w] ++ canonSeg φ b (w.1 + 1) d.1 (le_of_lt d.2) ++ [v₁ φ (!b) d]) ++
        [v₂ φ (!b) d] := by
  have hd_le : d.1 + 1 ≤ 2 * n := Nat.succ_le_of_lt d.2
  rw [canonSeg_split φ b (c.1 - u.1) u.1 c.1 (d.1 + 1) rfl (le_of_lt h1) (by omega) hd_le]
  rw [canonSeg_split φ b (w.1 - c.1) c.1 w.1 (d.1 + 1) rfl (le_of_lt h2) (by omega) hd_le]
  rw [canonSeg_split φ b (d.1 - w.1) w.1 d.1 (d.1 + 1) rfl (le_of_lt h3) (by omega) hd_le]
  rw [canonSeg_cons φ b h1 (le_of_lt c.2)]
  rw [canonSeg_cons φ b h2 (le_of_lt w.2)]
  rw [canonSeg_cons φ b h3 (le_of_lt d.2)]
  rw [canonSeg_cons φ b (by omega : d.1 < d.1 + 1) hd_le]
  rw [canonSeg_eq_nil φ b (le_refl (d.1 + 1)) hd_le]
  simp [List.append_assoc]

private theorem r_symm {V : Type} {G : SimpleGraph V} {n : ℕ} {hn : 2 ≤ n}
    {φ : Fin (2 * n) ≃ V} {τ : Fin (2 * n) → Fin (2 * n)} {S : Finset (Fin (2 * n))} {b : Bool}
    (x y : V × Fin 2)
    (h : (G □ (⊤ : SimpleGraph (Fin 2))).Adj x y ∧ AllowedEdge n hn φ τ S b s(x, y)) :
    (G □ (⊤ : SimpleGraph (Fin 2))).Adj y x ∧ AllowedEdge n hn φ τ S b s(y, x) :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

private theorem r_rung {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n))) (b : Bool)
    (i : Fin (2 * n)) (hi : ¬(i ∈ S ↔ b = true)) :
    (G □ (⊤ : SimpleGraph (Fin 2))).Adj (v₁ φ (!b) i) (v₂ φ (!b) i) ∧
      AllowedEdge n hn φ τ S b s(v₁ φ (!b) i, v₂ φ (!b) i) := by
  constructor
  · rw [boxProd_adj]
    right
    exact ⟨layer₁_ne_layer₂ (!b) i.1, rfl⟩
  · left
    refine ⟨i, ?_, ?_⟩
    · cases b <;> tauto
    · have hm : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
      rcases hm with h | h <;> cases b <;> simp [v₁, v₂, layer₁, layer₂, h, Sym2.eq_swap]

private theorem r_step {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n))) (b : Bool)
    (hcyc : ∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
    (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) :
    (G □ (⊤ : SimpleGraph (Fin 2))).Adj (v₂ φ (!b) i) (v₁ φ (!b) ⟨i.1 + 1, hi⟩) ∧
      AllowedEdge n hn φ τ S b s(v₂ φ (!b) i, v₁ φ (!b) ⟨i.1 + 1, hi⟩) := by
  have hmod : (⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin (2 * n)) = ⟨i.1 + 1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  have hlyr : layer₂ (!b) i.1 = layer₁ (!b) (i.1 + 1) := layer₂_eq_layer₁_succ (!b) i.1
  constructor
  · rw [boxProd_adj]
    left
    dsimp [v₂, v₁]
    exact ⟨by simpa [hmod] using hcyc i, hlyr⟩
  · right; left
    refine ⟨i, ?_⟩
    dsimp [v₂, v₁]
    rw [hmod, ← hlyr]

private theorem r_wrap {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n))) (b : Bool)
    (hcyc : ∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) :
    (G □ (⊤ : SimpleGraph (Fin 2))).Adj
        (v₂ φ (!b) ⟨2 * n - 1, by omega⟩) (v₁ φ (!b) ⟨0, by omega⟩) ∧
      AllowedEdge n hn φ τ S b
        s(v₂ φ (!b) ⟨2 * n - 1, by omega⟩, v₁ φ (!b) ⟨0, by omega⟩) := by
  let last : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let zero : Fin (2 * n) := ⟨0, by omega⟩
  have hmod : (⟨(last.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt last.2)⟩ : Fin (2 * n)) = zero := by
    ext; dsimp [last, zero]
    have h1 : 2 * n - 1 + 1 = 2 * n := by omega
    rw [h1, Nat.mod_self]
  have hlyr : layer₂ (!b) (2 * n - 1) = layer₁ (!b) 0 := by
    have hm : (2 * n - 1) % 2 = 1 := by omega
    cases b <;> simp [layer₂, layer₁, hm]
  constructor
  · rw [boxProd_adj]
    left
    dsimp [v₂, v₁]
    exact ⟨by simpa [last, zero, hmod] using hcyc last, hlyr⟩
  · right; left
    refine ⟨last, ?_⟩
    dsimp [v₂, v₁, last, zero] at hmod ⊢
    rw [hmod, hlyr]

private theorem r_chord_same {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n))) (b : Bool)
    {u : Fin (2 * n)} (hadj : G.Adj (φ u) (φ (τ u)))
    (hu : u ∈ S ↔ b = true) (hp : u.1 % 2 = (τ u).1 % 2) :
    ((G □ (⊤ : SimpleGraph (Fin 2))).Adj (v₁ φ (!b) u) (v₁ φ (!b) (τ u)) ∧
      AllowedEdge n hn φ τ S b s(v₁ φ (!b) u, v₁ φ (!b) (τ u))) ∧
    ((G □ (⊤ : SimpleGraph (Fin 2))).Adj (v₂ φ (!b) u) (v₂ φ (!b) (τ u)) ∧
      AllowedEdge n hn φ τ S b s(v₂ φ (!b) u, v₂ φ (!b) (τ u))) := by
  obtain ⟨hl1, hl2⟩ := layer_eq_of_mod_eq (!b) hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [boxProd_adj]; left; exact ⟨hadj, hl1⟩
  · right; right; refine ⟨u, layer₁ (!b) u.1, hu, ?_⟩; dsimp [v₁]; rw [← hl1]
  · rw [boxProd_adj]; left; exact ⟨hadj, hl2⟩
  · right; right; refine ⟨u, layer₂ (!b) u.1, hu, ?_⟩; dsimp [v₂]; rw [← hl2]

private theorem r_chord_cross {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)) (S : Finset (Fin (2 * n))) (b : Bool)
    {u : Fin (2 * n)} (hadj : G.Adj (φ u) (φ (τ u)))
    (hu : u ∈ S ↔ b = true) (hp : u.1 % 2 ≠ (τ u).1 % 2) :
    ((G □ (⊤ : SimpleGraph (Fin 2))).Adj (v₁ φ (!b) u) (v₂ φ (!b) (τ u)) ∧
      AllowedEdge n hn φ τ S b s(v₁ φ (!b) u, v₂ φ (!b) (τ u))) ∧
    ((G □ (⊤ : SimpleGraph (Fin 2))).Adj (v₂ φ (!b) u) (v₁ φ (!b) (τ u)) ∧
      AllowedEdge n hn φ τ S b s(v₂ φ (!b) u, v₁ φ (!b) (τ u))) := by
  obtain ⟨hl1, hl2⟩ := layer_cross_of_mod_ne (!b) hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [boxProd_adj]; left; exact ⟨hadj, hl1⟩
  · right; right; refine ⟨u, layer₁ (!b) u.1, hu, ?_⟩; dsimp [v₁, v₂]; rw [← hl1]
  · rw [boxProd_adj]; left; exact ⟨hadj, hl2⟩
  · right; right; refine ⟨u, layer₂ (!b) u.1, hu, ?_⟩; dsimp [v₁, v₂]; rw [← hl2]

set_option maxHeartbeats 800000 in
private theorem buildSeg_spec {V : Type} {G : SimpleGraph V}
    (n : ℕ) (hn : 2 ≤ n) (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n))
    (hcyc : ∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
    (hτ : ∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i)))
    (S : Finset (Fin (2 * n))) (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    (b : Bool)
    (hgad : ∀ (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
      (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
        (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
        Crosses τ u c₁ → Crosses τ u c₂ → c₁ = c₂) ∧
      ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c → ¬Crosses τ u c) →
        u.1 % 2 = (τ u).1 % 2) ∧
      (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c → Crosses τ u c →
        u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)) :
    ∀ (fuel lo hi : ℕ) (hhi : hi ≤ 2 * n),
      hi - lo ≤ fuel → IsClosed S τ b lo hi →
      SegSpec (fun x y => (G □ (⊤ : SimpleGraph (Fin 2))).Adj x y ∧ AllowedEdge n hn φ τ S b s(x, y))
        φ b lo hi hhi (buildSeg φ τ S b fuel lo hi hhi)
  | 0, lo, hi, hhi, hfuel, _ => by
    have hle : hi ≤ lo := by omega
    unfold buildSeg
    rw [SegSpec, canonSeg_eq_nil φ b hle hhi]
    exact ⟨List.Perm.refl [], fun hlt => absurd hlt (by omega)⟩
  | fuel + 1, lo, hi, hhi, hfuel, hcl => by
    let R := fun x y : V × Fin 2 =>
      (G □ (⊤ : SimpleGraph (Fin 2))).Adj x y ∧ AllowedEdge n hn φ τ S b s(x, y)
    have hstep : ∀ (i : Fin (2 * n)) (hi' : i.1 + 1 < 2 * n), R (v₂ φ (!b) i) (v₁ φ (!b) ⟨i.1 + 1, hi'⟩) :=
      fun i hi' => r_step hn φ τ S b hcyc i hi'
    have hinv : ∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i := fun i => ⟨(hτ i).1, (hτ i).2.1⟩
    unfold buildSeg
    by_cases hlt : lo < hi
    · rw [dif_pos hlt]
      let u : Fin (2 * n) := ⟨lo, Nat.lt_of_lt_of_le hlt hhi⟩
      dsimp only
      by_cases hu : (u ∈ S ↔ b = true)
      · rw [dif_pos hu]
        let w := τ u
        by_cases hw : lo < w.1 ∧ w.1 < hi
        · rw [dif_pos hw]
          by_cases hex : ∃ c : Fin (2 * n), (c ∈ S ↔ b = true) ∧ c < τ c ∧ Crosses τ u c
          · rw [dif_pos hex]
            let c := Classical.choose hex
            let d := τ c
            by_cases hord : lo < c.1 ∧ c.1 < w.1 ∧ w.1 < d.1 ∧ d.1 < hi
            · rw [dif_pos hord]
              obtain ⟨hc, hclt, hcr⟩ := Classical.choose_spec hex
              have hult : u < w := Fin.lt_def.mpr hw.1
              have huniq_u := (hgad u hu hult).1
              have huniq_c := (hgad c hc hclt).1
              obtain ⟨_, _, hcl1, hcl2, hcl3, hcl4⟩ :=
                closed_crossed hS hinv hlt hhi hcl hu hc hclt hcr huniq_u huniq_c
              have ih1 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (lo + 1) c.1 (by omega) (by omega) hcl1
              have ih2 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (c.1 + 1) w.1 (by omega) (by omega) hcl2
              have ih3 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (w.1 + 1) d.1 (by omega) (by omega) hcl3
              have ih4 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (d.1 + 1) hi hhi (by omega) hcl4
              obtain ⟨hS1_p, hS1_ne, hS1_hd, hS1_lst, hS1_ch⟩ := bridge_spec hstep u c (by dsimp [u]; exact hord.1) ih1
              obtain ⟨hS2_p, hS2_ne, hS2_hd, hS2_lst, hS2_ch⟩ := bridge_spec hstep c w hord.2.1 ih2
              obtain ⟨hS3_p, hS3_ne, hS3_hd, hS3_lst, hS3_ch⟩ := bridge_spec hstep w d hord.2.2.1 ih3
              obtain ⟨hS1r_p, hS1r_ne, hS1r_hd, hS1r_lst, hS1r_ch⟩ :=
                rev_chain_spec r_symm hS1_p hS1_ne hS1_hd hS1_lst hS1_ch
              obtain ⟨hS2r_p, hS2r_ne, hS2r_hd, hS2r_lst, hS2r_ch⟩ :=
                rev_chain_spec r_symm hS2_p hS2_ne hS2_hd hS2_lst hS2_ch
              obtain ⟨hS3r_p, hS3r_ne, hS3r_hd, hS3r_lst, hS3r_ch⟩ :=
                rev_chain_spec r_symm hS3_p hS3_ne hS3_hd hS3_lst hS3_ch
              have hpar_or := (hgad u hu hult).2.2 c hc hclt hcr
              have hcan_eq := canonSeg_block3_eq φ b u c w d hord.1 hord.2.1 hord.2.2.1
              split_ifs with hp_both hp_u
              · -- Subcase G6: both chords even
                obtain ⟨hu_12, hu_21⟩ := r_chord_cross hn φ τ S b (hτ u).2.2.2.2 hu hp_both.1
                obtain ⟨hc_12, hc_21⟩ := r_chord_cross hn φ τ S b (hτ c).2.2.2.2 hc hp_both.2
                obtain ⟨hb_ne, hb_hd, hb_lst, hb_ch⟩ :=
                  block3_chain (v₁ φ (!b) u) (v₂ φ (!b) d) hS3_ne hS2_ne hS1_ne hS3_ch hS2_ch hS1_ch
                    (by rw [hS3_hd]; exact hu_12)
                    (by rw [hS3_lst, hS2_hd]; exact r_symm _ _ hc_21)
                    (by rw [hS2_lst, hS1_hd]; exact r_symm _ _ hu_21)
                    (by rw [hS1_lst]; exact hc_12)
                have hb_perm : ([v₁ φ (!b) u] ++ ([v₂ φ (!b) w] ++ buildSeg φ τ S b fuel (w.1 + 1) d.1 (by omega) ++ [v₁ φ (!b) d]) ++
                    ([v₂ φ (!b) c] ++ buildSeg φ τ S b fuel (c.1 + 1) w.1 (by omega) ++ [v₁ φ (!b) w]) ++
                    ([v₂ φ (!b) u] ++ buildSeg φ τ S b fuel (lo + 1) c.1 (by omega) ++ [v₁ φ (!b) c]) ++
                    [v₂ φ (!b) d]).Perm (canonSeg φ b lo (d.1 + 1) (by omega)) := by
                  change ([v₁ φ (!b) u] ++ _ ++ _ ++ _ ++ [v₂ φ (!b) d]).Perm (canonSeg φ b u.1 (d.1 + 1) _)
                  rw [hcan_eq]
                  simp only [List.append_assoc]
                  exact List.Perm.append_left [v₁ φ (!b) u]
                    (by simpa [List.append_assoc] using (perm_reorder_321 hS1_p hS2_p hS3_p).append (List.Perm.refl [v₂ φ (!b) d]))
                exact append_tail_spec hstep (by omega : lo < d.1 + 1) (by omega : d.1 + 1 ≤ hi) hhi
                  hb_perm hb_ne hb_hd (hb_lst.trans (congrArg (v₂ φ (!b)) (Fin.ext (Nat.add_sub_cancel _ 1).symm))) hb_ch ih4
              · -- Subcase G5a: u-w even, c-d odd
                have hp_c : c.1 % 2 = d.1 % 2 := Classical.not_not.mp (fun hnc => hp_both ⟨hp_u, hnc⟩)
                obtain ⟨hu_12, hu_21⟩ := r_chord_cross hn φ τ S b (hτ u).2.2.2.2 hu hp_u
                obtain ⟨hc_11, hc_22⟩ := r_chord_same hn φ τ S b (hτ c).2.2.2.2 hc hp_c
                obtain ⟨hb_ne, hb_hd, hb_lst, hb_ch⟩ :=
                  block3_chain (v₁ φ (!b) u) (v₂ φ (!b) d) hS3_ne hS1r_ne hS2r_ne hS3_ch hS1r_ch hS2r_ch
                    (by rw [hS3_hd]; exact hu_12)
                    (by rw [hS3_lst, hS1r_hd]; exact r_symm _ _ hc_11)
                    (by rw [hS1r_lst, hS2r_hd]; exact hu_21)
                    (by rw [hS2r_lst]; exact hc_22)
                have hb_perm : ([v₁ φ (!b) u] ++ ([v₂ φ (!b) w] ++ buildSeg φ τ S b fuel (w.1 + 1) d.1 (by omega) ++ [v₁ φ (!b) d]) ++
                    ([v₂ φ (!b) u] ++ buildSeg φ τ S b fuel (lo + 1) c.1 (by omega) ++ [v₁ φ (!b) c]).reverse ++
                    ([v₂ φ (!b) c] ++ buildSeg φ τ S b fuel (c.1 + 1) w.1 (by omega) ++ [v₁ φ (!b) w]).reverse ++
                    [v₂ φ (!b) d]).Perm (canonSeg φ b lo (d.1 + 1) (by omega)) := by
                  change ([v₁ φ (!b) u] ++ _ ++ _ ++ _ ++ [v₂ φ (!b) d]).Perm (canonSeg φ b u.1 (d.1 + 1) _)
                  rw [hcan_eq]
                  simp only [List.append_assoc]
                  exact List.Perm.append_left [v₁ φ (!b) u]
                    (by simpa [List.append_assoc] using (perm_reorder_312 hS1r_p hS2r_p hS3_p).append (List.Perm.refl [v₂ φ (!b) d]))
                exact append_tail_spec hstep (by omega : lo < d.1 + 1) (by omega : d.1 + 1 ≤ hi) hhi
                  hb_perm hb_ne hb_hd (hb_lst.trans (congrArg (v₂ φ (!b)) (Fin.ext (Nat.add_sub_cancel _ 1).symm))) hb_ch ih4
              · -- Subcase G5b: u-w odd, c-d even
                let _ := hp_both
                have hp_u_eq : u.1 % 2 = w.1 % 2 := Classical.not_not.mp hp_u
                have hp_c_ne : c.1 % 2 ≠ d.1 % 2 := hpar_or.resolve_left hp_u
                obtain ⟨hu_11, hu_22⟩ := r_chord_same hn φ τ S b (hτ u).2.2.2.2 hu hp_u_eq
                obtain ⟨hc_12, hc_21⟩ := r_chord_cross hn φ τ S b (hτ c).2.2.2.2 hc hp_c_ne
                obtain ⟨hb_ne, hb_hd, hb_lst, hb_ch⟩ :=
                  block3_chain (v₁ φ (!b) u) (v₂ φ (!b) d) hS2r_ne hS3r_ne hS1_ne hS2r_ch hS3r_ch hS1_ch
                    (by rw [hS2r_hd]; exact hu_11)
                    (by rw [hS2r_lst, hS3r_hd]; exact hc_21)
                    (by rw [hS3r_lst, hS1_hd]; exact r_symm _ _ hu_22)
                    (by rw [hS1_lst]; exact hc_12)
                have hb_perm : ([v₁ φ (!b) u] ++ ([v₂ φ (!b) c] ++ buildSeg φ τ S b fuel (c.1 + 1) w.1 (by omega) ++ [v₁ φ (!b) w]).reverse ++
                    ([v₂ φ (!b) w] ++ buildSeg φ τ S b fuel (w.1 + 1) d.1 (by omega) ++ [v₁ φ (!b) d]).reverse ++
                    ([v₂ φ (!b) u] ++ buildSeg φ τ S b fuel (lo + 1) c.1 (by omega) ++ [v₁ φ (!b) c]) ++
                    [v₂ φ (!b) d]).Perm (canonSeg φ b lo (d.1 + 1) (by omega)) := by
                  change ([v₁ φ (!b) u] ++ _ ++ _ ++ _ ++ [v₂ φ (!b) d]).Perm (canonSeg φ b u.1 (d.1 + 1) _)
                  rw [hcan_eq]
                  simp only [List.append_assoc]
                  exact List.Perm.append_left [v₁ φ (!b) u]
                    (by simpa [List.append_assoc] using (perm_reorder_231 hS1_p hS2r_p hS3r_p).append (List.Perm.refl [v₂ φ (!b) d]))
                exact append_tail_spec hstep (by omega : lo < d.1 + 1) (by omega : d.1 + 1 ≤ hi) hhi
                  hb_perm hb_ne hb_hd (hb_lst.trans (congrArg (v₂ φ (!b)) (Fin.ext (Nat.add_sub_cancel _ 1).symm))) hb_ch ih4
            · exfalso
              obtain ⟨hc, hclt, hcr⟩ := Classical.choose_spec hex
              have hult : u < τ u := Fin.lt_def.mpr hw.1
              have ⟨_, hord_true, _, _, _, _⟩ :=
                closed_crossed hS hinv hlt hhi hcl hu hc hclt hcr (hgad u hu hult).1 (hgad c hc hclt).1
              exact hord hord_true
          · rw [dif_neg hex]
            have hno : ∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c → ¬Crosses τ u c :=
              fun c hc hclt hcr => hex ⟨c, hc, hclt, hcr⟩
            obtain ⟨_, hcl1, hcl2⟩ := closed_uncrossed hS hinv hlt hhi hcl hu hno
            have ih1 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (lo + 1) w.1 (by omega) (by omega) hcl1
            have ih2 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (w.1 + 1) hi hhi (by omega) hcl2
            obtain ⟨hSm_p, hSm_ne, hSm_hd, hSm_lst, hSm_ch⟩ := bridge_spec hstep u w hw.1 ih1
            obtain ⟨hSmr_p, hSmr_ne, hSmr_hd, hSmr_lst, hSmr_ch⟩ :=
              rev_chain_spec r_symm hSm_p hSm_ne hSm_hd hSm_lst hSm_ch
            have hp_eq : u.1 % 2 = w.1 % 2 := (hgad u hu (Fin.lt_def.mpr hw.1)).2.1 hno
            obtain ⟨hu_11, hu_22⟩ := r_chord_same hn φ τ S b (hτ u).2.2.2.2 hu hp_eq
            obtain ⟨hb_ne, hb_hd, hb_lst, hb_ch⟩ :=
              block1_chain (v₁ φ (!b) u) (v₂ φ (!b) w) hSmr_ne hSmr_ch
                (by rw [hSmr_hd]; exact hu_11)
                (by rw [hSmr_lst]; exact hu_22)
            have hb_perm : ([v₁ φ (!b) u] ++ ([v₂ φ (!b) u] ++ buildSeg φ τ S b fuel (lo + 1) w.1 (by omega) ++ [v₁ φ (!b) w]).reverse ++
                [v₂ φ (!b) w]).Perm (canonSeg φ b lo (w.1 + 1) (by omega)) := by
              change ([v₁ φ (!b) u] ++ _ ++ [v₂ φ (!b) w]).Perm (canonSeg φ b u.1 (w.1 + 1) _)
              rw [canonSeg_block1_eq φ b u w hw.1]
              exact ((List.Perm.refl [v₁ φ (!b) u]).append hSmr_p).append (List.Perm.refl [v₂ φ (!b) w])
            exact append_tail_spec hstep (by omega : lo < w.1 + 1) (by omega : w.1 + 1 ≤ hi) hhi
              hb_perm hb_ne hb_hd (hb_lst.trans (congrArg (v₂ φ (!b)) (Fin.ext (Nat.add_sub_cancel _ 1).symm))) hb_ch ih2
        · exfalso
          have hw_in : lo ≤ (τ u).1 ∧ (τ u).1 < hi := (hcl u hu).mp ⟨le_refl lo, hlt⟩
          have hw_ne : (τ u).1 ≠ lo := fun h => (hτ u).2.1 (Fin.ext h)
          exact hw ⟨by omega, hw_in.2⟩
      · rw [dif_neg hu]
        have hcl1 := closed_skip hS (Nat.lt_of_lt_of_le hlt hhi) hcl hu
        have ih1 := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad fuel (lo + 1) hi hhi (by omega) hcl1
        have hcan1 : canonSeg φ b lo (lo + 1) (by omega) = [v₁ φ (!b) u, v₂ φ (!b) u] := by
          rw [canonSeg_cons φ b (by omega : lo < lo + 1) (by omega),
              canonSeg_eq_nil φ b (le_refl (lo + 1)) (by omega)]
          simp [u]
        have hb_perm : [v₁ φ (!b) u, v₂ φ (!b) u].Perm (canonSeg φ b lo (lo + 1) (by omega)) := by
          rw [hcan1]
        have hb_ch : AdjChain R [v₁ φ (!b) u, v₂ φ (!b) u] := ⟨r_rung hn φ τ S b u hu, trivial⟩
        exact append_tail_spec hstep (by omega : lo < lo + 1) (by omega : lo + 1 ≤ hi) hhi
          hb_perm (List.cons_ne_nil _ _) rfl (by simp) hb_ch ih1
    · rw [dif_neg hlt, SegSpec, canonSeg_eq_nil φ b (by omega) hhi]
      exact ⟨List.Perm.refl [], fun hlt' => absurd hlt' hlt⟩

private theorem branch_cycle_exists {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 2 ≤ n)
    (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n))
    (hcyc : ∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
    (hτ : ∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i)))
    (S : Finset (Fin (2 * n))) (hS : ∀ i, i ∈ S ↔ τ i ∈ S)
    (b : Bool)
    (hgad : ∀ (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
      (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
        (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
        Crosses τ u c₁ → Crosses τ u c₂ → c₁ = c₂) ∧
      ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c → ¬Crosses τ u c) →
        u.1 % 2 = (τ u).1 % 2) ∧
      (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c → Crosses τ u c →
        u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)) :
    ∃ (x : V × Fin 2) (w : (G □ (⊤ : SimpleGraph (Fin 2))).Walk x x),
      w.IsHamiltonianCycle ∧ ∀ e ∈ w.edges, AllowedEdge n hn φ τ S b e := by
  let L := buildSeg φ τ S b (2 * n) 0 (2 * n) (le_refl _)
  have hspec := buildSeg_spec n hn φ τ hcyc hτ S hS b hgad (2 * n) 0 (2 * n) (le_refl _)
    (by omega) (closed_root S τ b)
  obtain ⟨hperm, hpos⟩ := hspec
  obtain ⟨hne, hhd, hlst, hch⟩ := hpos (by omega)
  have hcan_len : (canonSeg φ b 0 (2 * n) (le_refl _)).length = 4 * n := by
    rw [canonSeg_length φ b (2 * n) 0 (2 * n) (by omega) (le_refl _)]
    omega
  have hL_len : L.length = 4 * n := hperm.length_eq.trans hcan_len
  have hL_nodup : L.Nodup := hperm.nodup_iff.mpr (canonSeg_nodup φ b (2 * n) 0 (2 * n) (by omega) (le_refl _))
  have hcardV : Fintype.card V = 2 * n := (Fintype.card_congr φ).symm.trans (Fintype.card_fin (2 * n))
  have hcardW : Fintype.card (V × Fin 2) = 4 * n := by
    rw [Fintype.card_prod, hcardV, Fintype.card_fin]
    omega
  apply ham_cycle_of_chain_list (G □ (⊤ : SimpleGraph (Fin 2))) (AllowedEdge n hn φ τ S b) L
    (hcardW.trans hL_len.symm) (by omega) hL_nodup hne hch
  rw [hlst, hhd]
  exact r_wrap hn φ τ S b hcyc

end OMA.Proof_opg_prism_r1_h1_r1_h1

theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1.H1 := by
  intro V _ _ G _ n hn φ τ hr hcyc hτ ⟨S, hS, hgad⟩
  obtain ⟨x, a, ha, ha_edges⟩ :=
    OMA.Proof_opg_prism_r1_h1_r1_h1.branch_cycle_exists G n hn φ τ hcyc hτ S hS true (hgad true)
  obtain ⟨y, b, hb, hb_edges⟩ :=
    OMA.Proof_opg_prism_r1_h1_r1_h1.branch_cycle_exists G n hn φ τ hcyc hτ S hS false (hgad false)
  have hτ_short : ∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) :=
    fun i => ⟨(hτ i).1, (hτ i).2.1, (hτ i).2.2.1, (hτ i).2.2.2.1⟩
  exact OMA.Proof_opg_prism_r1_h1_r1_h1.decomp_of_disjoint_cycles G n φ hr a b ha hb
    (fun e hea heb =>
      OMA.Proof_opg_prism_r1_h1_r1_h1.allowedEdge_disjoint n hn φ τ hτ_short S hS e
        (ha_edges e hea) (hb_edges e heb))
